import Propagation

namespace TurmiteLean.Highways.Frontier.LRRLRLLRRRLLLLLR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-358,-478,15,8⟩,0x8367ffdfff3ffffffffffffff9fff,⟨[.left,.right,.right,.left,.right,.left,.left,.right,.right,.right,.left,.left,.left,.left,.left,.right],by decide⟩,(-2,-2)⟩
def clock : Nat := 375860591
def period : Nat := 308

def a0 : Packed := ⟨(-348,-471),.west,0xb0000000000080400000000000b0a090a0a0a0c0a0603000000000506070708080809090603000000000506050505050708080804000000020304030303030404040403010000000000010101010000000001010000000000000000000000000000000000000000000000000000000000000000⟩
def a64 : Packed := ⟨(-346,-473),.east,0xc0000000000080400000000000d0c0b0c0b0b0d0b06030000000006090b0a0b0a0a0a0a0805010000000607070706070808080a07010000020304030303040505050504010000000000010101010101010101010000000000000000000000000000000000000000000000000000000000000000⟩
def a128 : Packed := ⟨(-354,-475),.east,0xc0000000000080400000000000d0c0b0c0b0b0d0b070400000000070b0d0c0c0b0b0b0b0a0601000000070a0a0a08080a0a0a0b07010000020407050404050707070605010000000102020101020202020202010000000000000000000000000000000000000000000000000000000000000000⟩
def a192 : Packed := ⟨(-350,-477),.west,0xc0000000000080400000000000d0c0b0c0b0b0d0b070401010000070b0d0c0c0b0b0b0b0a0703010000070a0a0a08080a0a0a0c08020100030507050505050707070705020100020404050504030303030303030100010202030302010101010101010100000000000000000000000000000000⟩
def a256 : Packed := ⟨(-354,-475),.east,0xc0000000000090500010100000d0c0b0c0b0b0d0b080704030100070b0d0c0c0b0b0b0b0a0908040000070a0a0a08080a0a0a0c0a060300030507050505050707070809060300020404050504040404040506060300010202030302020202020202020100000000000000000000000000000000⟩
def a308 : Packed := ⟨(-350,-473),.west,0xc0000000000090500010100000d0c0b0c0b0b0d0b080704030100070b0d0c0d0b0b0b0b0a0908040000070a0a0b0a090a0a0a0c0a060300030507050607070808080909060300020404050605050505070808080400010202030403030303040404040301000000000001010101000000000101⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a256 64 := Zone.leg (by decide +kernel)
theorem part256 : band.Leg a256 a308 52 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a308 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 (Zone.Leg.append part192 part256)))
theorem closes : band.checked a0 a308 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LRRLRLLRRRLLLLLR
#print axioms TurmiteLean.Highways.Frontier.LRRLRLLRRRLLLLLR.prepared
#print axioms TurmiteLean.Highways.Frontier.LRRLRLLRRRLLLLLR.blank_if_entry
