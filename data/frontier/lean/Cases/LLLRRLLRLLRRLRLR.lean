import Propagation

namespace TurmiteLean.Highways.Frontier.LLLRRLLRLLRRLRLR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨481,-801,9,11⟩,0x603c7c7fffffffefe7f3f1f0,⟨[.left,.left,.left,.right,.right,.left,.left,.right,.left,.left,.right,.right,.left,.right,.left,.right],by decide⟩,(2,-2)⟩
def clock : Nat := 2260956140
def period : Nat := 276

def a0 : Packed := ⟨(482,-792),.south,0x1020000000000000002070d010000000001060a0e000000000002070c01060600000103070c02080f00000105080b0f0d0700000105090d090400000001020707030000000000010101010000000000000000000000000000000000000000⟩
def a64 : Packed := ⟨(486,-800),.south,0x1020000000000000002070e020000000001060b0f000000000002080d01070700000103090f040b1100000105090f1410080000020609100d0500000002050a09040000000000040502010000000000000101000000000000000000000000⟩
def a128 : Packed := ⟨(486,-796),.north,0x1020000000000000002070e020000000001060b0f000000000002080d010707000001030910050b11000102070e141610080001050a0f160f0500000105090d0b050000000102070702010000000001010101000000000000000000000000⟩
def a192 : Packed := ⟨(486,-798),.north,0x1020000000000000002070e020000000001060b0f000000010103090d010707000105070a10050b110002060b0f141610080002060a10170f0500000206090d0d0700000002060b0804030000000105050302000000000101010100000000⟩
def a256 : Packed := ⟨(484,-794),.south,0x2030000000000000004090e020000000102080d0f0000000102060b0d010707000106090c11050b110002070c11161610080103070c12180f05000105080b0f0d0700000105090d0904030000010207070302000000000101010100000000⟩
def a276 : Packed := ⟨(484,-794),.south,0x2030000000000000004090e020000000102080e100000000102070d110407070001060a0e14070b110002070c11161610080103070c12180f05000105080b0f0d0700000105090d0904030000010207070302000000000101010100000000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a256 64 := Zone.leg (by decide +kernel)
theorem part256 : band.Leg a256 a276 20 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a276 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 (Zone.Leg.append part192 part256)))
theorem closes : band.checked a0 a276 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLLRRLLRLLRRLRLR
#print axioms TurmiteLean.Highways.Frontier.LLLRRLLRLLRRLRLR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLLRRLLRLLRRLRLR.blank_if_entry
