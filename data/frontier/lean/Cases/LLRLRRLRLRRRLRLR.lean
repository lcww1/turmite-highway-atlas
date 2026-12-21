import Propagation

namespace TurmiteLean.Highways.Frontier.LLRLRRLRLRRRLRLR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-303,840,10,7⟩,0xff3fffffffffffc7c,⟨[.left,.left,.right,.left,.right,.right,.left,.right,.left,.right,.right,.right,.left,.right,.left,.right],by decide⟩,(-2,2)⟩
def clock : Nat := 1440200282
def period : Nat := 196

def a0 : Packed := ⟨(-295,841),.north,0x10102020000000203040303050200000104090805050301000006090c0a0805030100000000000c080405020000⟩
def a64 : Packed := ⟨(-297,843),.north,0x101000000020201010103040200000307060605060702000003080e0c070704010000070b0f0d0905030100000000000d090405020000⟩
def a128 : Packed := ⟨(-297,843),.north,0x203030202020002020104080705050200030706080b0a0704020003080e0d090a06030200070b0f0d0906050200000000000d090405020000⟩
def a192 : Packed := ⟨(-297,841),.south,0x10102020000000203040303050202020104090805050301030706090c0a0805030103080e0e0a0c08040502070b0f0d0d0c080302020000000d0c0807030000⟩
def a196 : Packed := ⟨(-297,843),.north,0x10102020000000203040303050202020104090805050301030706090c0a0805030103080e0f0b0c08040502070b0f0e0e0c080302020000000d0c0807030000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a196 4 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a196 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 part192))
theorem closes : band.checked a0 a196 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLRLRRLRLRRRLRLR
#print axioms TurmiteLean.Highways.Frontier.LLRLRRLRLRRRLRLR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRLRRLRLRRRLRLR.blank_if_entry
