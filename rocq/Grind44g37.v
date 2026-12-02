(* ================================================================= *)
(* Phase 76: CASCADE76 segments CASCADE76bl. *)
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
               Grind44g36.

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

Lemma CASCADE76bl : forall w,
  hsteps (HB [17673; 11383; 1459; 421; 266; 40; 14; 5] 16157 1 3 (repeat (1, 2) 269246 ++ (2926546, 2) :: (1, 1) :: repeat (1, 2) 6576371 ++ (8294373, 2) :: (1, 1) :: repeat (1, 2) 38254748 ++ (38748266, 2) :: (1, 1) :: repeat (1, 2) 363295464 ++ (88507374, 2) :: (1, 1) :: repeat (1, 2) 1891086269 ++ (6400829691, 2) :: (1, 1) :: repeat (1, 2) 17718333323 ++ (24559577453, 2) :: (1, 1) :: repeat (1, 2) 107243133895 ++ (723394497327, 2) :: (1, 1) :: repeat (1, 2) 1461530728775 ++ (1654313605995, 2) :: (1, 1) :: repeat (1, 2) 8516349784692 ++ w) 1)
         (HB [17673; 11383; 1459; 421; 266; 40; 14; 5] 285403 1 538495 ((2926546, 2) :: (1, 1) :: repeat (1, 2) 6576371 ++ (8294373, 2) :: (1, 1) :: repeat (1, 2) 38254748 ++ (38748266, 2) :: (1, 1) :: repeat (1, 2) 363295464 ++ (88507374, 2) :: (1, 1) :: repeat (1, 2) 1891086269 ++ (6400829691, 2) :: (1, 1) :: repeat (1, 2) 17718333323 ++ (24559577453, 2) :: (1, 1) :: repeat (1, 2) 107243133895 ++ (723394497327, 2) :: (1, 1) :: repeat (1, 2) 1461530728775 ++ (1654313605995, 2) :: (1, 1) :: repeat (1, 2) 8516349784692 ++ w) 1).
Proof.
  intro w.
  replace 285403 with (16157 + 269246)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  replace 538495 with (3 + 2 * 269246)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  (* step 1792: M pop12 (269246,) *)
  apply (pop12 269246 [17673; 11383; 1459; 421; 266; 40; 14; 5] 16157 3 ((2926546, 2) :: (1, 1) :: repeat (1, 2) 6576371 ++ (8294373, 2) :: (1, 1) :: repeat (1, 2) 38254748 ++ (38748266, 2) :: (1, 1) :: repeat (1, 2) 363295464 ++ (88507374, 2) :: (1, 1) :: repeat (1, 2) 1891086269 ++ (6400829691, 2) :: (1, 1) :: repeat (1, 2) 17718333323 ++ (24559577453, 2) :: (1, 1) :: repeat (1, 2) 107243133895 ++ (723394497327, 2) :: (1, 1) :: repeat (1, 2) 1461530728775 ++ (1654313605995, 2) :: (1, 1) :: repeat (1, 2) 8516349784692 ++ w) 1); closearith.
Qed.

(* CASCADE76bm: steps 1793-1848 of the CASCADE76 chain. *)
