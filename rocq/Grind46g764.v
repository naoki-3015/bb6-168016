(* ================================================================= *)
(* Phase 78: CASCADE78 segments CASCADE78ate. *)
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
               Grind46g763.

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

Lemma CASCADE78ate : forall w,
  hsteps (HB [23243; 14537; 1715; 1259; 223; 113; 0] 27021 1 3 (repeat (1, 2) 115095 ++ (106553, 2) :: (1, 1) :: repeat (1, 2) 606987 ++ (1434232, 2) :: (1, 1) :: repeat (1, 2) 4966106 ++ (139076, 2) :: (1, 1) :: repeat (1, 2) 20776182 ++ (22917899, 2) :: (1, 1) :: repeat (1, 2) 169807928 ++ (183666160, 2) :: (1, 1) :: repeat (1, 2) 1184348454 ++ (9418134959, 2) :: (1, 1) :: repeat (1, 2) 26316019268 ++ (40285902844, 2) :: (1, 1) :: repeat (1, 2) 200934202143 ++ (163962161359, 2) :: (1, 1) :: repeat (1, 2) 1034906998331 ++ (2267416180156, 2) :: (1, 1) :: repeat (1, 2) 7838800057222 ++ (2935927024185, 2) :: (1, 1) :: repeat (1, 2) 37374026350768 ++ w) 1)
         (HB [23243; 14537; 1715; 1259; 223; 113; 0] 142116 1 230193 ((106553, 2) :: (1, 1) :: repeat (1, 2) 606987 ++ (1434232, 2) :: (1, 1) :: repeat (1, 2) 4966106 ++ (139076, 2) :: (1, 1) :: repeat (1, 2) 20776182 ++ (22917899, 2) :: (1, 1) :: repeat (1, 2) 169807928 ++ (183666160, 2) :: (1, 1) :: repeat (1, 2) 1184348454 ++ (9418134959, 2) :: (1, 1) :: repeat (1, 2) 26316019268 ++ (40285902844, 2) :: (1, 1) :: repeat (1, 2) 200934202143 ++ (163962161359, 2) :: (1, 1) :: repeat (1, 2) 1034906998331 ++ (2267416180156, 2) :: (1, 1) :: repeat (1, 2) 7838800057222 ++ (2935927024185, 2) :: (1, 1) :: repeat (1, 2) 37374026350768 ++ w) 1).
Proof.
  intro w.
  replace 142116 with (27021 + 115095)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  replace 230193 with (3 + 2 * 115095)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  (* step 32400: M pop12 (115095,) *)
  apply (pop12 115095 [23243; 14537; 1715; 1259; 223; 113; 0] 27021 3 ((106553, 2) :: (1, 1) :: repeat (1, 2) 606987 ++ (1434232, 2) :: (1, 1) :: repeat (1, 2) 4966106 ++ (139076, 2) :: (1, 1) :: repeat (1, 2) 20776182 ++ (22917899, 2) :: (1, 1) :: repeat (1, 2) 169807928 ++ (183666160, 2) :: (1, 1) :: repeat (1, 2) 1184348454 ++ (9418134959, 2) :: (1, 1) :: repeat (1, 2) 26316019268 ++ (40285902844, 2) :: (1, 1) :: repeat (1, 2) 200934202143 ++ (163962161359, 2) :: (1, 1) :: repeat (1, 2) 1034906998331 ++ (2267416180156, 2) :: (1, 1) :: repeat (1, 2) 7838800057222 ++ (2935927024185, 2) :: (1, 1) :: repeat (1, 2) 37374026350768 ++ w) 1); closearith.
Qed.

(* CASCADE78atf: steps 32401-32406 of the CASCADE78 chain. *)
