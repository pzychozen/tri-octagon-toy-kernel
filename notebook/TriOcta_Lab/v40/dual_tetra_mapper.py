# dual_tetra_mapper.py
import numpy as np
from dataclasses import dataclass

def _base_tetra_vertices() -> np.ndarray:
    return np.array([
        [ 1.0,  1.0,  1.0],
        [ 1.0, -1.0, -1.0],
        [-1.0,  1.0, -1.0],
        [-1.0, -1.0,  1.0],
    ])

@dataclass
class DualTetraConfig:
    scale: float = 1.5
    throat_radius: float = 1.0

def dual_tetra_vertices(config: DualTetraConfig):
    base = _base_tetra_vertices() * config.scale
    return base, -base

def map_history_to_dual_tetra(history, config: DualTetraConfig):
    """
    Use tri-octagon basis coordinates (u,x,y) to embed the trajectory.

      history["uxy_coords"]: [c_u, c_x, c_y] per step.
      X = c_x, Y = c_y, Z = c_u.
    """
    uxy = np.asarray(history["uxy_coords"])   # shape (T, 3)
    c_u = uxy[:, 0]
    c_x = uxy[:, 1]
    c_y = uxy[:, 2]

    path = np.stack([c_x, c_y, c_u], axis=1)

    radii = np.linalg.norm(path, axis=1)
    max_r = np.max(radii) + 1e-9
    factor = config.throat_radius / max_r
    path_scaled = path * factor

    tetra_A, tetra_B = dual_tetra_vertices(config)
    return path_scaled, tetra_A, tetra_B
