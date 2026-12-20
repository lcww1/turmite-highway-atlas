import Propagation

namespace TurmiteLean.Highways.Frontier.LLRRLLLLLRRRLLLL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨67,411,10,8⟩,0xff3feffbfefffff6f81e,⟨[.left,.left,.right,.right,.left,.left,.left,.left,.left,.right,.right,.right,.left,.left,.left,.left],by decide⟩,(2,2)⟩
def clock : Nat := 261062083
def period : Nat := 312

def a0 : Packed := ⟨(68,411),.east,0x101010101000000000102040303040000000102090b0a0b0a07000001050d0200030008000001000a010505030000000000000b030c0800⟩
def a64 : Packed := ⟨(74,415),.west,0x101020201010100000101080905030304000001030a110d0b0b0a07000104070f0502040008000102000a020606040000000000000b030c0900⟩
def a128 : Packed := ⟨(70,411),.east,0x101020200000000000102040504020100000102090b07040405000001060e120e0c0c0c080001060a100604050109000102000b040908040000000000000c050e0900⟩
def a192 : Packed := ⟨(70,415),.west,0x2020202000000000002040909040201000002040b0f0e070405000002070f13110f0c0c080001060a110a07050109000102000b080e09040000000000000c070f0900⟩
def a256 : Packed := ⟨(70,417),.west,0x101010100000000000102040303020000000102090a09090402010001040b110f0f09040500010408101413110c0c080102060a120c08050109000102000b090f09040000000000000c070f0900⟩
def a312 : Packed := ⟨(70,413),.east,0x101010101010000000102040303040201000102090b0a0b0a07020001050d1210131008050001050a111515130d0c080102060b130c08060109000102000b090f09040000000000000c070f0900⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a256 64 := Zone.leg (by decide +kernel)
theorem part256 : band.Leg a256 a312 56 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a312 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 (Zone.Leg.append part192 part256)))
theorem closes : band.checked a0 a312 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLRRLLLLLRRRLLLL
#print axioms TurmiteLean.Highways.Frontier.LLRRLLLLLRRRLLLL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRRLLLLLRRRLLLL.blank_if_entry
