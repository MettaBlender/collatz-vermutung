import Collatz.CycleMinDefs

/-! Satz 151, Block 2: Abstieg für alle Zahlen in `[131072, 196608)` (Kernel-Prüfung). -/

namespace Collatz

theorem dk2_0 : dscChk 131072 4096 = true := by decide +kernel
theorem dk2_1 : dscChk 135168 4096 = true := by decide +kernel
theorem dk2_2 : dscChk 139264 4096 = true := by decide +kernel
theorem dk2_3 : dscChk 143360 4096 = true := by decide +kernel
theorem dk2_4 : dscChk 147456 4096 = true := by decide +kernel
theorem dk2_5 : dscChk 151552 4096 = true := by decide +kernel
theorem dk2_6 : dscChk 155648 4096 = true := by decide +kernel
theorem dk2_7 : dscChk 159744 4096 = true := by decide +kernel
theorem dk2_8 : dscChk 163840 4096 = true := by decide +kernel
theorem dk2_9 : dscChk 167936 4096 = true := by decide +kernel
theorem dk2_10 : dscChk 172032 4096 = true := by decide +kernel
theorem dk2_11 : dscChk 176128 4096 = true := by decide +kernel
theorem dk2_12 : dscChk 180224 4096 = true := by decide +kernel
theorem dk2_13 : dscChk 184320 4096 = true := by decide +kernel
theorem dk2_14 : dscChk 188416 4096 = true := by decide +kernel
theorem dk2_15 : dscChk 192512 4096 = true := by decide +kernel

theorem dkc2_0 : dscChk 131072 4096 = true := dk2_0
theorem dkc2_1 : dscChk 131072 8192 = true :=
  dscChk_append (a := 131072) 4096 4096 dkc2_0 dk2_1
theorem dkc2_2 : dscChk 131072 12288 = true :=
  dscChk_append (a := 131072) 8192 4096 dkc2_1 dk2_2
theorem dkc2_3 : dscChk 131072 16384 = true :=
  dscChk_append (a := 131072) 12288 4096 dkc2_2 dk2_3
theorem dkc2_4 : dscChk 131072 20480 = true :=
  dscChk_append (a := 131072) 16384 4096 dkc2_3 dk2_4
theorem dkc2_5 : dscChk 131072 24576 = true :=
  dscChk_append (a := 131072) 20480 4096 dkc2_4 dk2_5
theorem dkc2_6 : dscChk 131072 28672 = true :=
  dscChk_append (a := 131072) 24576 4096 dkc2_5 dk2_6
theorem dkc2_7 : dscChk 131072 32768 = true :=
  dscChk_append (a := 131072) 28672 4096 dkc2_6 dk2_7
theorem dkc2_8 : dscChk 131072 36864 = true :=
  dscChk_append (a := 131072) 32768 4096 dkc2_7 dk2_8
theorem dkc2_9 : dscChk 131072 40960 = true :=
  dscChk_append (a := 131072) 36864 4096 dkc2_8 dk2_9
theorem dkc2_10 : dscChk 131072 45056 = true :=
  dscChk_append (a := 131072) 40960 4096 dkc2_9 dk2_10
theorem dkc2_11 : dscChk 131072 49152 = true :=
  dscChk_append (a := 131072) 45056 4096 dkc2_10 dk2_11
theorem dkc2_12 : dscChk 131072 53248 = true :=
  dscChk_append (a := 131072) 49152 4096 dkc2_11 dk2_12
theorem dkc2_13 : dscChk 131072 57344 = true :=
  dscChk_append (a := 131072) 53248 4096 dkc2_12 dk2_13
theorem dkc2_14 : dscChk 131072 61440 = true :=
  dscChk_append (a := 131072) 57344 4096 dkc2_13 dk2_14
theorem dkc2_15 : dscChk 131072 65536 = true :=
  dscChk_append (a := 131072) 61440 4096 dkc2_14 dk2_15

/-- Block 2 vollständig. -/
theorem dkBlock2 : dscChk 131072 65536 = true := dkc2_15

end Collatz
