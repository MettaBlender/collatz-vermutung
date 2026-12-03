import Collatz.CycleMinDefs

/-! Satz 151, Block 15: Abstieg für alle Zahlen in `[983040, 1048576)` (Kernel-Prüfung). -/

namespace Collatz

theorem dk15_0 : dscChk 983040 4096 = true := by decide +kernel
theorem dk15_1 : dscChk 987136 4096 = true := by decide +kernel
theorem dk15_2 : dscChk 991232 4096 = true := by decide +kernel
theorem dk15_3 : dscChk 995328 4096 = true := by decide +kernel
theorem dk15_4 : dscChk 999424 4096 = true := by decide +kernel
theorem dk15_5 : dscChk 1003520 4096 = true := by decide +kernel
theorem dk15_6 : dscChk 1007616 4096 = true := by decide +kernel
theorem dk15_7 : dscChk 1011712 4096 = true := by decide +kernel
theorem dk15_8 : dscChk 1015808 4096 = true := by decide +kernel
theorem dk15_9 : dscChk 1019904 4096 = true := by decide +kernel
theorem dk15_10 : dscChk 1024000 4096 = true := by decide +kernel
theorem dk15_11 : dscChk 1028096 4096 = true := by decide +kernel
theorem dk15_12 : dscChk 1032192 4096 = true := by decide +kernel
theorem dk15_13 : dscChk 1036288 4096 = true := by decide +kernel
theorem dk15_14 : dscChk 1040384 4096 = true := by decide +kernel
theorem dk15_15 : dscChk 1044480 4096 = true := by decide +kernel

theorem dkc15_0 : dscChk 983040 4096 = true := dk15_0
theorem dkc15_1 : dscChk 983040 8192 = true :=
  dscChk_append (a := 983040) 4096 4096 dkc15_0 dk15_1
theorem dkc15_2 : dscChk 983040 12288 = true :=
  dscChk_append (a := 983040) 8192 4096 dkc15_1 dk15_2
theorem dkc15_3 : dscChk 983040 16384 = true :=
  dscChk_append (a := 983040) 12288 4096 dkc15_2 dk15_3
theorem dkc15_4 : dscChk 983040 20480 = true :=
  dscChk_append (a := 983040) 16384 4096 dkc15_3 dk15_4
theorem dkc15_5 : dscChk 983040 24576 = true :=
  dscChk_append (a := 983040) 20480 4096 dkc15_4 dk15_5
theorem dkc15_6 : dscChk 983040 28672 = true :=
  dscChk_append (a := 983040) 24576 4096 dkc15_5 dk15_6
theorem dkc15_7 : dscChk 983040 32768 = true :=
  dscChk_append (a := 983040) 28672 4096 dkc15_6 dk15_7
theorem dkc15_8 : dscChk 983040 36864 = true :=
  dscChk_append (a := 983040) 32768 4096 dkc15_7 dk15_8
theorem dkc15_9 : dscChk 983040 40960 = true :=
  dscChk_append (a := 983040) 36864 4096 dkc15_8 dk15_9
theorem dkc15_10 : dscChk 983040 45056 = true :=
  dscChk_append (a := 983040) 40960 4096 dkc15_9 dk15_10
theorem dkc15_11 : dscChk 983040 49152 = true :=
  dscChk_append (a := 983040) 45056 4096 dkc15_10 dk15_11
theorem dkc15_12 : dscChk 983040 53248 = true :=
  dscChk_append (a := 983040) 49152 4096 dkc15_11 dk15_12
theorem dkc15_13 : dscChk 983040 57344 = true :=
  dscChk_append (a := 983040) 53248 4096 dkc15_12 dk15_13
theorem dkc15_14 : dscChk 983040 61440 = true :=
  dscChk_append (a := 983040) 57344 4096 dkc15_13 dk15_14
theorem dkc15_15 : dscChk 983040 65536 = true :=
  dscChk_append (a := 983040) 61440 4096 dkc15_14 dk15_15

/-- Block 15 vollständig. -/
theorem dkBlock15 : dscChk 983040 65536 = true := dkc15_15

end Collatz
