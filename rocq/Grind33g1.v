(* ================================================================= *)
(* Phase 65: CASCADE65 segments CASCADE65b. *)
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
               Grind33s Grind33.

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

Lemma CASCADE65b : forall w,
  hsteps (HB [9823275; 5805225; 994087; 525874; 62734; 13141; 6734; 532; 64; 5] 37351354 1 68161607 (repeat (1, 2) 335853941 ++ (1043013388, 2) :: (1, 1) :: repeat (1, 2) 2439552174 ++ w) 1)
         (HB [9823275; 5805225; 994087; 525874; 62734; 13141; 6734; 532; 64; 5] 373205295 1 739869489 ((1043013388, 2) :: (1, 1) :: repeat (1, 2) 2439552174 ++ w) 1).
Proof.
  intro w.
  rewrite S65rb1.
  rewrite S65rb2.
  (* step 9: M pop12 (335853941,) *)
  apply (pop12 335853941 [9823275; 5805225; 994087; 525874; 62734; 13141; 6734; 532; 64; 5] 37351354 68161607 ((1043013388, 2) :: (1, 1) :: repeat (1, 2) 2439552174 ++ w) 1); exact S65rb3.
Qed.

(* CASCADE65c: steps 10-16 of the CASCADE65 chain. *)
