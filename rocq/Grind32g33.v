(* ================================================================= *)
(* Phase 64: CASCADE64 segments CASCADE64bn. *)
(* ================================================================= *)

Require Import List Bool Arith Lia ZArith.
Import ListNotations.
Require Import TM Sections Mirror TokenPass Recoord Era Esc Dev
               Grind Grind2 Grind3 Grind4 Grind5 Grind6 Grind7 Grind8
               Grind9 Grind10 Grind11 Grind12 Grind13 Grind14 Grind15
               Grind16 Grind17 Grind18 Grind19 Grind20 Grind21 Grind22
               Grind23 Grind24 Grind25 Grind26 Grind26a Grind26b
               Grind26c Grind26d Grind26e Grind26f Grind26g Grind27a
               Grind27b Grind27c Grind27d Grind27e Grind27f Grind27g
               Grind32s Grind32g32.

(* Section equality: componentwise, arithmetic leaves by lia.      *)
Ltac sec_eq :=
  repeat (first [ solve [reflexivity] | solve [lia] | f_equal ]).

(* Closed-numeral arithmetic: literals >= 7426 are parsed as       *)
(* Nat.of_num_uint atoms, which lia cannot relate to variables;    *)
(* for purely closed <= goals the boolean check decides them.      *)
Ltac closearith :=
  first [ lia
        | cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc];
          try (rewrite !Nat.tail_mul_spec); nia ].

Lemma CASCADE64bn : forall w,
  hsteps (HB [2299338; 312957; 168026; 19450; 5591; 3692; 468; 49; 14; 5] 3729260 1 6154310 (repeat (1, 2) 1 ++ (1, 1) :: repeat (1, 2) 13963244 ++ (11447438, 2) :: (1, 1) :: repeat (1, 2) 130856035 ++ (580382081, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1)
         (HB [2299338; 312957; 168026; 19450; 5591; 3692; 468; 49; 14; 5] 3729261 1 6154312 ((1, 1) :: repeat (1, 2) 13963244 ++ (11447438, 2) :: (1, 1) :: repeat (1, 2) 130856035 ++ (580382081, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1).
Proof.
  intro w.
  rewrite S64rbn1.
  rewrite S64rbn2.
  (* step 2195: M pop12 (1,) *)
  apply (pop12 1 [2299338; 312957; 168026; 19450; 5591; 3692; 468; 49; 14; 5] 3729260 6154310 ((1, 1) :: repeat (1, 2) 13963244 ++ (11447438, 2) :: (1, 1) :: repeat (1, 2) 130856035 ++ (580382081, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1); exact S64rbn3.
Qed.

(* CASCADE64bo: steps 2196-2196 of the CASCADE64 chain. *)
