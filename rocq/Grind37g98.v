(* ================================================================= *)
(* Phase 69: CASCADE69 segments CASCADE69ey. *)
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
               Grind37g97.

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

Lemma CASCADE69ey : forall w,
  hsteps (HB [61202; 6274; 1118; 185; 122; 20; 0] 112718 1 45147 (repeat (1, 2) 353165 ++ (934764, 2) :: (1, 1) :: repeat (1, 2) 12273606 ++ (100573240, 2) :: (1, 1) :: repeat (1, 2) 218388371 ++ (325197965, 2) :: (1, 1) :: repeat (1, 2) 1337309012 ++ (130744078, 2) :: (1, 1) :: repeat (1, 2) 10116407536 ++ (1574823210, 2) :: (1, 1) :: repeat (1, 2) 52629703876 ++ w) 1)
         (HB [61202; 6274; 1118; 185; 122; 20; 0] 465883 1 751477 ((934764, 2) :: (1, 1) :: repeat (1, 2) 12273606 ++ (100573240, 2) :: (1, 1) :: repeat (1, 2) 218388371 ++ (325197965, 2) :: (1, 1) :: repeat (1, 2) 1337309012 ++ (130744078, 2) :: (1, 1) :: repeat (1, 2) 10116407536 ++ (1574823210, 2) :: (1, 1) :: repeat (1, 2) 52629703876 ++ w) 1).
Proof.
  intro w.
  replace 465883 with (112718 + 353165)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  replace 751477 with (45147 + 2 * 353165)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  (* step 4318: M pop12 (353165,) *)
  apply (pop12 353165 [61202; 6274; 1118; 185; 122; 20; 0] 112718 45147 ((934764, 2) :: (1, 1) :: repeat (1, 2) 12273606 ++ (100573240, 2) :: (1, 1) :: repeat (1, 2) 218388371 ++ (325197965, 2) :: (1, 1) :: repeat (1, 2) 1337309012 ++ (130744078, 2) :: (1, 1) :: repeat (1, 2) 10116407536 ++ (1574823210, 2) :: (1, 1) :: repeat (1, 2) 52629703876 ++ w) 1); closearith.
Qed.

(* CASCADE69ez: steps 4319-4325 of the CASCADE69 chain. *)
