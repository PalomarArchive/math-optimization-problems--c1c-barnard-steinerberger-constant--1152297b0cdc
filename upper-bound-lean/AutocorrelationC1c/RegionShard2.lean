module

public import AutocorrelationC1c.RegionCheckCore

@[expose] public section

namespace AutocorrelationC1c

theorem regionPhi_ok_2 : verifyRegionPhi 2 = true := by decide

theorem regionGLo_2_0 : verifyRegionGChunk 2 (dualRegions[2]!).aLoNum 0 = true := by decide
theorem regionGLo_2_1 : verifyRegionGChunk 2 (dualRegions[2]!).aLoNum 64 = true := by decide
theorem regionGLo_2_2 : verifyRegionGChunk 2 (dualRegions[2]!).aLoNum 128 = true := by decide
theorem regionGLo_2_3 : verifyRegionGChunk 2 (dualRegions[2]!).aLoNum 192 = true := by decide
theorem regionGLo_2_4 : verifyRegionGChunk 2 (dualRegions[2]!).aLoNum 256 = true := by decide
theorem regionGLo_2_5 : verifyRegionGChunk 2 (dualRegions[2]!).aLoNum 320 = true := by decide
theorem regionGLo_ok_2 : verifyRegionGAll 2 (dualRegions[2]!).aLoNum = true := by
  simp [verifyRegionGAll, regionGLo_2_0, regionGLo_2_1, regionGLo_2_2, regionGLo_2_3, regionGLo_2_4, regionGLo_2_5]

theorem regionGHi_2_0 : verifyRegionGChunk 2 (dualRegions[2]!).aHiNum 0 = true := by decide
theorem regionGHi_2_1 : verifyRegionGChunk 2 (dualRegions[2]!).aHiNum 64 = true := by decide
theorem regionGHi_2_2 : verifyRegionGChunk 2 (dualRegions[2]!).aHiNum 128 = true := by decide
theorem regionGHi_2_3 : verifyRegionGChunk 2 (dualRegions[2]!).aHiNum 192 = true := by decide
theorem regionGHi_2_4 : verifyRegionGChunk 2 (dualRegions[2]!).aHiNum 256 = true := by decide
theorem regionGHi_2_5 : verifyRegionGChunk 2 (dualRegions[2]!).aHiNum 320 = true := by decide
theorem regionGHi_ok_2 : verifyRegionGAll 2 (dualRegions[2]!).aHiNum = true := by
  simp [verifyRegionGAll, regionGHi_2_0, regionGHi_2_1, regionGHi_2_2, regionGHi_2_3, regionGHi_2_4, regionGHi_2_5]

end AutocorrelationC1c
