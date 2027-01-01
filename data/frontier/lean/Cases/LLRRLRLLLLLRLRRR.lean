import Propagation

namespace TurmiteLean.Highways.Frontier.LLRRLRLLLLLRLRRR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨2596,88,11,11⟩,0x1fe3fe7fcff9ffbff7ffffbf73fe370,⟨[.left,.left,.right,.right,.left,.right,.left,.left,.left,.left,.left,.right,.left,.right,.right,.right],by decide⟩,(2,2)⟩
def clock : Nat := 62126072143
def period : Nat := 356

def a0 : Packed := ⟨(2596,91),.east,0x101010000000000000000010505000000000101010101060b080000000105050204060b0e0000000207090606090a0c0f000002070c0d0a080b0001000002070c000c090b0000000002090c0a0c0e0e0000000001000d0b0c00000000⟩
def a64 : Packed := ⟨(2600,93),.west,0x101010100000000000000010505020000000000000001060905000000000101010406090c0800000001050505080a0f1000000002070907070b0d0e10000002070c0d0a080b0002000002070c000c090b0000000002090c0a0c0e0e0000000001000d0b0c00000000⟩
def a128 : Packed := ⟨(2604,91),.west,0x101010100000000000000010505020000000101010101060905000000010505020406090c0800000207090606090a0f10000002070b0a08080b0d0e100002060a0c0d0a080b0002000205080c000c090b00000001040a0c0a0c0e0e0000000102000d0b0c00000000⟩
def a192 : Packed := ⟨(2602,95),.east,0x202010100000000000000030706030000000101010102070b060000000105050204060a0e0900000207090606090b1111000002070b0a080a0e0e0e100002070a0c0d0d0c0c00020002070a0c000e0c0c00000001050c0e0d0e0f0f0000000102000f0e0d00000000⟩
def a256 : Packed := ⟨(2606,91),.east,0x101010100000000000000010505020100000000000001060906030000000202010406090b060000000307060609080a0e09000003090a0808090b1111000003080b0a080a0e0e0e100004080a0c0d0d0c0c00020104080a0c000e0c0c00000102050c0e0d0e0f0f0000000102000f0e0d00000000⟩
def a320 : Packed := ⟨(2602,93),.west,0x101010100000000000000010505020100000101010101060906030000010505020406090b060000020709060609080a0e090002070b0b0808090b11110002070b0c0a080a0e0e0e1002090c0a0c0d0d0c0c000201080d0b0c000e0c0c00000103070d0e0d0e0f0f0000000102000f0e0d00000000⟩
def a356 : Packed := ⟨(2598,93),.east,0x101010100000000000000010505020100000101010101060b080300000105050204060b0e0700000207090606090a0c0f0a0002070c0d0a080b0d11120002070c0e0c090b0f0e0e1002090c0a0c0e0e0c0c000201080d0b0c000e0c0c00000103070d0e0d0e0f0f0000000102000f0e0d00000000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a256 64 := Zone.leg (by decide +kernel)
theorem part256 : band.Leg a256 a320 64 := Zone.leg (by decide +kernel)
theorem part320 : band.Leg a320 a356 36 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a356 period :=
  (Zone.Leg.append (Zone.Leg.append part0 (Zone.Leg.append part64 part128)) (Zone.Leg.append part192 (Zone.Leg.append part256 part320)))
theorem closes : band.checked a0 a356 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLRRLRLLLLLRLRRR
#print axioms TurmiteLean.Highways.Frontier.LLRRLRLLLLLRLRRR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRRLRLLLLLRLRRR.blank_if_entry
