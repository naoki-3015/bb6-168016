(* ================================================================= *)
(* Phase 76: CASCADE76 segments CASCADE76aj. *)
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
               Grind44g16.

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

Lemma CASCADE76aj : forall w,
  hsteps (HB [53883; 33182; 6244; 933; 510; 185; 122; 20; 0] 387 1 3 (repeat (1, 2) 161246 ++ (124744, 2) :: (1, 1) :: repeat (1, 2) 1180085 ++ (2260289, 2) :: (1, 1) :: repeat (1, 2) 8433540 ++ (153512510, 2) :: (1, 1) :: repeat (1, 2) 363295464 ++ (88507374, 2) :: (1, 1) :: repeat (1, 2) 1891086269 ++ (6400829691, 2) :: (1, 1) :: repeat (1, 2) 17718333323 ++ (24559577453, 2) :: (1, 1) :: repeat (1, 2) 107243133895 ++ (723394497327, 2) :: (1, 1) :: repeat (1, 2) 1461530728775 ++ (1654313605995, 2) :: (1, 1) :: repeat (1, 2) 8516349784692 ++ w) 1)
         (HB [53883; 33182; 6244; 933; 510; 185; 122; 20; 0] 161633 1 322495 ((124744, 2) :: (1, 1) :: repeat (1, 2) 1180085 ++ (2260289, 2) :: (1, 1) :: repeat (1, 2) 8433540 ++ (153512510, 2) :: (1, 1) :: repeat (1, 2) 363295464 ++ (88507374, 2) :: (1, 1) :: repeat (1, 2) 1891086269 ++ (6400829691, 2) :: (1, 1) :: repeat (1, 2) 17718333323 ++ (24559577453, 2) :: (1, 1) :: repeat (1, 2) 107243133895 ++ (723394497327, 2) :: (1, 1) :: repeat (1, 2) 1461530728775 ++ (1654313605995, 2) :: (1, 1) :: repeat (1, 2) 8516349784692 ++ w) 1).
Proof.
  intro w.
  replace 161633 with (387 + 161246)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  replace 322495 with (3 + 2 * 161246)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  (* step 1222: M pop12 (161246,) *)
  apply (pop12 161246 [53883; 33182; 6244; 933; 510; 185; 122; 20; 0] 387 3 ((124744, 2) :: (1, 1) :: repeat (1, 2) 1180085 ++ (2260289, 2) :: (1, 1) :: repeat (1, 2) 8433540 ++ (153512510, 2) :: (1, 1) :: repeat (1, 2) 363295464 ++ (88507374, 2) :: (1, 1) :: repeat (1, 2) 1891086269 ++ (6400829691, 2) :: (1, 1) :: repeat (1, 2) 17718333323 ++ (24559577453, 2) :: (1, 1) :: repeat (1, 2) 107243133895 ++ (723394497327, 2) :: (1, 1) :: repeat (1, 2) 1461530728775 ++ (1654313605995, 2) :: (1, 1) :: repeat (1, 2) 8516349784692 ++ w) 1); closearith.
Qed.

(* CASCADE76ak: steps 1223-1229 of the CASCADE76 chain. *)
