import Collatz.CycleMinDefs

/-! Satz 151, Block 5: Abstieg für alle Zahlen in `[327680, 393216)` (Kernel-Prüfung). -/

namespace Collatz

theorem dk5_0 : dscChk 327680 4096 = true := by decide +kernel
theorem dk5_1 : dscChk 331776 4096 = true := by decide +kernel
theorem dk5_2 : dscChk 335872 4096 = true := by decide +kernel
theorem dk5_3 : dscChk 339968 4096 = true := by decide +kernel
theorem dk5_4 : dscChk 344064 4096 = true := by decide +kernel
theorem dk5_5 : dscChk 348160 4096 = true := by decide +kernel
theorem dk5_6 : dscChk 352256 4096 = true := by decide +kernel
theorem dk5_7 : dscChk 356352 4096 = true := by decide +kernel
theorem dk5_8 : dscChk 360448 4096 = true := by decide +kernel
theorem dk5_9 : dscChk 364544 4096 = true := by decide +kernel
theorem dk5_10 : dscChk 368640 4096 = true := by decide +kernel
theorem dk5_11 : dscChk 372736 4096 = true := by decide +kernel
theorem dk5_12 : dscChk 376832 4096 = true := by decide +kernel
theorem dk5_13 : dscChk 380928 4096 = true := by decide +kernel
theorem dk5_14 : dscChk 385024 4096 = true := by decide +kernel
theorem dk5_15 : dscChk 389120 4096 = true := by decide +kernel

theorem dkc5_0 : dscChk 327680 4096 = true := dk5_0
theorem dkc5_1 : dscChk 327680 8192 = true :=
  dscChk_append (a := 327680) 4096 4096 dkc5_0 dk5_1
theorem dkc5_2 : dscChk 327680 12288 = true :=
  dscChk_append (a := 327680) 8192 4096 dkc5_1 dk5_2
theorem dkc5_3 : dscChk 327680 16384 = true :=
  dscChk_append (a := 327680) 12288 4096 dkc5_2 dk5_3
theorem dkc5_4 : dscChk 327680 20480 = true :=
  dscChk_append (a := 327680) 16384 4096 dkc5_3 dk5_4
theorem dkc5_5 : dscChk 327680 24576 = true :=
  dscChk_append (a := 327680) 20480 4096 dkc5_4 dk5_5
theorem dkc5_6 : dscChk 327680 28672 = true :=
  dscChk_append (a := 327680) 24576 4096 dkc5_5 dk5_6
theorem dkc5_7 : dscChk 327680 32768 = true :=
  dscChk_append (a := 327680) 28672 4096 dkc5_6 dk5_7
theorem dkc5_8 : dscChk 327680 36864 = true :=
  dscChk_append (a := 327680) 32768 4096 dkc5_7 dk5_8
theorem dkc5_9 : dscChk 327680 40960 = true :=
  dscChk_append (a := 327680) 36864 4096 dkc5_8 dk5_9
theorem dkc5_10 : dscChk 327680 45056 = true :=
  dscChk_append (a := 327680) 40960 4096 dkc5_9 dk5_10
theorem dkc5_11 : dscChk 327680 49152 = true :=
  dscChk_append (a := 327680) 45056 4096 dkc5_10 dk5_11
theorem dkc5_12 : dscChk 327680 53248 = true :=
  dscChk_append (a := 327680) 49152 4096 dkc5_11 dk5_12
theorem dkc5_13 : dscChk 327680 57344 = true :=
  dscChk_append (a := 327680) 53248 4096 dkc5_12 dk5_13
theorem dkc5_14 : dscChk 327680 61440 = true :=
  dscChk_append (a := 327680) 57344 4096 dkc5_13 dk5_14
theorem dkc5_15 : dscChk 327680 65536 = true :=
  dscChk_append (a := 327680) 61440 4096 dkc5_14 dk5_15

/-- Block 5 vollständig. -/
theorem dkBlock5 : dscChk 327680 65536 = true := dkc5_15

end Collatz
