import Propagation

namespace TurmiteLean.Highways.Frontier.LLRRLLLLLLLRRRLL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨279,-333,12,8⟩,0x706fefffffbffcfecff0ff0,⟨[.left,.left,.right,.right,.left,.left,.left,.left,.left,.left,.left,.right,.right,.right,.left,.left],by decide⟩,(2,-2)⟩
def clock : Nat := 682167829
def period : Nat := 292

def a0 : Packed := ⟨(283,-326),.east,0xc020d00000000000001000b050b05030f0400000001040d07090107030100000001020b0e0e0c03000000000000010204040201000000000000000101010000000000000000000000000000000000000000000000000000000000⟩
def a64 : Packed := ⟨(287,-330),.east,0xd030e00000000000001000c070d06030f040000000205100b0a01070301000000020a15110e0c03000000000001090b05040201000000000001010202010000000000000000000000000000000000000000000000000000000000⟩
def a128 : Packed := ⟨(287,-330),.west,0xd030e00000000000102000c070d06030f040000010406100b0a01070301000002050d17110e0c030000000002040c130b040201000000000002040a09020000000000000000020201010000000000000000000000000000000000⟩
def a192 : Packed := ⟨(287,-330),.west,0xe040e00000000000102000d090e06030f04000001090c120c0a010703010000020a141a130f0c0300000000020710160e050201000000000106070b0a020000000000000101020201010000000000000000000000000000000000⟩
def a256 : Packed := ⟨(283,-328),.west,0xe040e00000000000102000d090e06030f04000102090c120c0b010703010001040b151b13100d0300000001040d17191006030100000001020b0e0e0c030000000000000102040402010000000000000001010101000000000000⟩
def a292 : Packed := ⟨(285,-328),.east,0xe040e00000000000102000d090e06041307000102090c120d0d030907050101040b151b15130f0400010101040d17191107030100000001020b0e0e0c030000000000000102040402010000000000000001010101000000000000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a256 64 := Zone.leg (by decide +kernel)
theorem part256 : band.Leg a256 a292 36 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a292 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 (Zone.Leg.append part192 part256)))
theorem closes : band.checked a0 a292 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLRRLLLLLLLRRRLL
#print axioms TurmiteLean.Highways.Frontier.LLRRLLLLLLLRRRLL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRRLLLLLLLRRRLL.blank_if_entry
