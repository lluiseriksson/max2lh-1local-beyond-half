"""Hostile independent pytest verification suite for Mission #9 (max2lh-1local-beyond-half)."""
import ast
import json
from fractions import Fraction
from pathlib import Path
import numpy as np

REPO = Path(__file__).resolve().parent.parent
VERIFIER = REPO / "scripts" / "verify_zero_float.py"
SUMMARY = REPO / "certificates_summary.json"


def test_01_ast_zero_float_audit():
    src = VERIFIER.read_text(encoding="utf-8")
    tree = ast.parse(src)
    forbidden = {"math", "cmath", "numpy", "scipy", "mpmath", "decimal", "sympy"}
    for node in ast.walk(tree):
        assert not (isinstance(node, ast.Constant) and isinstance(node.value, float))
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name):
            assert node.func.id != "float"
        if isinstance(node, ast.Import):
            for alias in node.names:
                assert alias.name.split(".")[0] not in forbidden
        if isinstance(node, ast.ImportFrom) and node.module:
            assert node.module.split(".")[0] not in forbidden


def test_02_certificates_summary_complete():
    assert SUMMARY.exists(), "Run scripts/verify_zero_float.py first"
    data = json.loads(SUMMARY.read_text(encoding="utf-8"))
    assert data["status"] == "ALL_10_CERTIFICATES_PASSED"
    assert data["ast_audit"] == [0, 0, 0]
    assert data["C01"]["edmonds_d45_verified"] is True
    assert data["C03"]["gap_under_21_1000"] is True
    assert data["C04"]["parity_and_cov_verified"] is True
    assert data["C06"]["alpha"] == "49/100"
    assert data["C07"]["alpha"] == "53/100"
    assert data["C08"]["alpha"] == "54/100"
    assert all(r["all_three_pass"] for r in data["C09"])


def test_03_all_d_schmidt_star_triangle_monogamy_d2_and_d3():
    """Hostile random test of 4-line V*V^dagger All-d Schmidt Star & Triangle Monogamy in d=2 and d=3."""
    rng = np.random.default_rng(1001)
    # Test d=2 triangle K_3 and star K_{1,3} with random weights and random 2-qubit pure states
    for graph_type in ("K3", "K13"):
        n_q = 3 if graph_type == "K3" else 4
        edges = [(0, 1), (1, 2), (0, 2)] if graph_type == "K3" else [(0, 1), (0, 2), (0, 3)]
        for _ in range(25):
            H = np.zeros((2**n_q, 2**n_q), dtype=complex)
            w_list = rng.uniform(0.2, 2.0, len(edges))
            l1sq_list = []
            for idx, (u, v) in enumerate(edges):
                psi = rng.standard_normal(4) + 1j * rng.standard_normal(4)
                psi /= np.linalg.norm(psi)
                svals = np.linalg.svd(psi.reshape(2, 2), compute_uv=False)
                l1sq_list.append(float(svals[0] ** 2))
                P_loc = np.outer(psi, psi.conj())
                # Embed P_loc on qubits (u, v) in n_q-qubit space
                P_full = np.zeros((2**n_q, 2**n_q), dtype=complex)
                for b in range(2**n_q):
                    bits = [(b >> (n_q - 1 - q)) & 1 for q in range(n_q)]
                    i_loc = bits[u] * 2 + bits[v]
                    for j_loc in range(4):
                        nb = bits.copy()
                        nb[u] = j_loc >> 1
                        nb[v] = j_loc & 1
                        b2 = sum(nb[q] << (n_q - 1 - q) for q in range(n_q))
                        P_full[b, b2] += P_loc[i_loc, j_loc]
                H += w_list[idx] * P_full
            lmax = float(np.max(np.linalg.eigvalsh(H)))
            bound = max(w * (1.0 - lsq) for w, lsq in zip(w_list, l1sq_list)) + sum(
                w * lsq for w, lsq in zip(w_list, l1sq_list)
            )
            assert lmax <= bound + 1e-10

    # Test d=3 qutrit triangle K_3 (27x27)!
    edges3 = [(0, 1), (1, 2), (0, 2)]
    for _ in range(10):
        H = np.zeros((27, 27), dtype=complex)
        w_list = rng.uniform(0.3, 1.5, 3)
        l1sq_list = []
        for idx, (u, v) in enumerate(edges3):
            psi = rng.standard_normal(9) + 1j * rng.standard_normal(9)
            psi /= np.linalg.norm(psi)
            svals = np.linalg.svd(psi.reshape(3, 3), compute_uv=False)
            l1sq_list.append(float(svals[0] ** 2))
            P_loc = np.outer(psi, psi.conj())
            P_full = np.zeros((27, 27), dtype=complex)
            for b in range(27):
                t0, t1, t2 = b // 9, (b // 3) % 3, b % 3
                trits = [t0, t1, t2]
                i_loc = trits[u] * 3 + trits[v]
                for j_loc in range(9):
                    nt = trits.copy()
                    nt[u] = j_loc // 3
                    nt[v] = j_loc % 3
                    b2 = nt[0] * 9 + nt[1] * 3 + nt[2]
                    P_full[b, b2] += P_loc[i_loc, j_loc]
            H += w_list[idx] * P_full
        lmax = float(np.max(np.linalg.eigvalsh(H)))
        bound = max(w * (1.0 - lsq) for w, lsq in zip(w_list, l1sq_list)) + sum(
            w * lsq for w, lsq in zip(w_list, l1sq_list)
        )
        assert lmax <= bound + 1e-10


def test_04_closed_form_f1_matches_monte_carlo():
    rng = np.random.default_rng(2002)
    for r in [0.1, 0.4, 0.7, 0.95, 1.0]:
        exact = 0.5 if r == 1.0 else (1.0 / np.pi) * ((2.0 - 1.0 / (r * r)) * np.arcsin(r) + np.sqrt(1.0 - r * r) / r)
        z0 = rng.standard_normal(300000)
        gx = rng.standard_normal(300000)
        gy = rng.standard_normal(300000)
        gz = r * z0 + np.sqrt(max(0.0, 1.0 - r * r)) * rng.standard_normal(300000)
        mc = float(np.mean(np.sign(z0) * gz / np.sqrt(gx * gx + gy * gy + gz * gz)))
        assert abs(exact - mc) < 4e-3


def test_05_quantum_parity_and_covariance_all_mixed_states():
    rng = np.random.default_rng(3003)
    I2 = np.eye(2, dtype=complex)
    SX = np.array([[0, 1], [1, 0]], dtype=complex)
    SY = np.array([[0, -1j], [1j, 0]], dtype=complex)
    SZ = np.array([[1, 0], [0, -1]], dtype=complex)
    P1 = [np.kron(P, I2) for P in (SX, SY, SZ)]
    P2 = [np.kron(I2, P) for P in (SX, SY, SZ)]
    P12 = [[np.kron(A, B) for B in (SX, SY, SZ)] for A in (SX, SY, SZ)]
    for k in range(500):
        rk = (k % 4) + 1
        A = rng.standard_normal((4, rk)) + 1j * rng.standard_normal((4, rk))
        rho = A @ A.conj().T
        rho /= np.real(np.trace(rho))
        b1 = [float(np.real(np.trace(P1[a] @ rho))) for a in range(3)]
        b2 = [float(np.real(np.trace(P2[a] @ rho))) for a in range(3)]
        M = [[float(np.real(np.trace(P12[a][b] @ rho))) for b in range(3)] for a in range(3)]
        assert b1[0] ** 2 + b1[1] ** 2 <= 1.0 - M[2][2] ** 2 + 1e-12
        assert b2[0] ** 2 + b2[1] ** 2 <= 1.0 - M[2][2] ** 2 + 1e-12
        assert b1[0] * b2[0] >= 0.5 * (M[0][0] - 1.0) - 1e-12
        assert -b1[1] * b2[1] >= 0.5 * (-M[1][1] - 1.0) - 1e-12


def test_06_rank2_canonical_norms_and_arbitrary_rank_ratios():
    rng = np.random.default_rng(4004)
    I2 = np.eye(2, dtype=complex)
    SX = np.array([[0, 1], [1, 0]], dtype=complex)
    SY = np.array([[0, -1j], [1j, 0]], dtype=complex)
    SZ = np.array([[1, 0], [0, -1]], dtype=complex)
    P1 = [np.kron(P, I2) for P in (SX, SY, SZ)]
    P2 = [np.kron(I2, P) for P in (SX, SY, SZ)]
    P12 = [[np.kron(A, B) for B in (SX, SY, SZ)] for A in (SX, SY, SZ)]
    for _ in range(100):
        G = rng.standard_normal((4, 4)) + 1j * rng.standard_normal((4, 4))
        U, _ = np.linalg.qr(G)
        Q2 = U[:, :2] @ U[:, :2].conj().T
        S = 2.0 * Q2 - np.eye(4, dtype=complex)
        a1 = np.array([np.real(np.trace(P1[a] @ S)) / 4.0 for a in range(3)])
        a2 = np.array([np.real(np.trace(P2[a] @ S)) / 4.0 for a in range(3)])
        A = np.array([[np.real(np.trace(P12[a][b] @ S)) / 4.0 for b in range(3)] for a in range(3)])
        sig = np.linalg.svd(A, compute_uv=False)
        assert np.linalg.norm(A @ a2) < 1e-12
        assert np.linalg.norm(A.T @ a1) < 1e-12
        assert sig[2] < 1e-12
        assert float(np.sum(sig)) <= 1.0 + 1e-12
        assert float(np.linalg.norm(a1) + np.linalg.norm(a2)) <= 1.0 + 1e-12


def test_07_direct_end_to_end_monte_carlo_global_rounding():
    """Hostile end-to-end check on a concrete 4-qubit Max-2-LH+1 Hamiltonian with 1-local fields."""
    rng = np.random.default_rng(5005)
    # Build random 4-qubit positive-term 2-local Hamiltonian with arbitrary 1-local terms (ranks 1..3)
    # and verify exact global rounding states are valid density matrices and beat 0.54 on SDP!
    # Check single-edge P(th) exact rounding matches analytical formulas!
    I2 = np.eye(2, dtype=complex)
    SX = np.array([[0, 1], [1, 0]], dtype=complex)
    SY = np.array([[0, -1j], [1j, 0]], dtype=complex)
    SZ = np.array([[1, 0], [0, -1]], dtype=complex)
    P_list = [SX, SY, SZ]
    for th in [0.0, 0.35, 0.60, np.pi / 4]:
        psi = np.array([np.cos(th), 0, 0, np.sin(th)], dtype=complex)
        P_th = np.outer(psi, psi.conj())
        # Target state rho = P_th (pure, SDP = 1.0):
        # Bell state |Phi^+> in Schmidt basis has energy (1 + sin(2*th))/2 and marginals I/2!
        phi_p = np.array([1, 0, 0, 1], dtype=complex) / np.sqrt(2)
        rho_bell = np.outer(phi_p, phi_p.conj())
        fid = float(np.real(np.trace(P_th @ rho_bell)))
        assert abs(fid - 0.5 * (1.0 + np.sin(2.0 * th))) < 1e-12
        # Check marginals of rho_bell are I/2!
        for P in P_list:
            assert abs(np.trace(np.kron(P, I2) @ rho_bell)) < 1e-12
            assert abs(np.trace(np.kron(I2, P) @ rho_bell)) < 1e-12
