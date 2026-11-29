(* ================================================================= *)
(* Phase 67: CASCADE67 segments CASCADE67ee. *)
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
               Grind35e38 Grind35e39 Grind35e40 Grind35e41 Grind35e42 Grind35e44 Grind35e46 Grind35e47 Grind35e48 Grind35e49 Grind35m6 Grind35m7 Grind35m8 Grind35g86.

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

Lemma CASCADE67ee : forall w,
  hsteps (HB [34706888; 5914039; 766483; 450144; 65401; 9011; 1391; 225; 48; 5] 194603524 1 299764541 ((350944095, 2) :: (1, 1) :: repeat (1, 2) 1725072764 ++ (1426706678, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1)
         (HB [194603524; 34706888; 5914039; 766483; 450144; 65401; 9011; 1391; 225; 48; 5] 299764540 1 350944094 (repeat (1, 2) 1 ++ (1, 1) :: repeat (1, 2) 1725072764 ++ (1426706678, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1).
Proof.
  intro w.
  (* step 3725: sTUP *)
  apply (hsteps_trans _ (HC [34706888; 5914039; 766483; 450144; 65401; 9011; 1391; 225; 48; 5] 194603524 299764540 2 ((350944093, 2) :: (1, 1) :: repeat (1, 2) 1725072764 ++ (1426706678, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1)).
  {
    rewrite NUM67X493.
    rewrite NUM67X494.
    apply (sTUP [34706888; 5914039; 766483; 450144; 65401; 9011; 1391; 225; 48; 5] 194603524 299764541 350944095 2 ((1, 1) :: repeat (1, 2) 1725072764 ++ (1426706678, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1); closearith.
  }
  (* step 3726: hGRIND_even 149882268 *)
  apply (hsteps_trans _ (HB [34706888; 5914039; 766483; 450144; 65401; 9011; 1391; 225; 48; 5] 194603523 1 299764540 ((2, 2) :: (350944093, 2) :: (1, 1) :: repeat (1, 2) 1725072764 ++ (1426706678, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1)).
  {
    rewrite NUM67X495.
    rewrite NUM67X496.
    apply (hGRIND_even 149882268 [34706888; 5914039; 766483; 450144; 65401; 9011; 1391; 225; 48; 5] 194603523 ((350944093, 2) :: (1, 1) :: repeat (1, 2) 1725072764 ++ (1426706678, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1); [exact P67u3726 | exact P67s3726].
  }
  (* step 3727: P TUP2_1 *)
  apply (hsteps_trans _ (HC [194603524; 34706888; 5914039; 766483; 450144; 65401; 9011; 1391; 225; 48; 5] 299764540 1 2 ((350944091, 2) :: (1, 1) :: repeat (1, 2) 1725072764 ++ (1426706678, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1)).
  {
    rewrite NUM67X497.
    rewrite NUM67X498.
    rewrite NUM67X499.
    apply (sTUP2_1 [34706888; 5914039; 766483; 450144; 65401; 9011; 1391; 225; 48; 5] 194603523 299764539 350944093 ((1, 1) :: repeat (1, 2) 1725072764 ++ (1426706678, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1); closearith.
  }
  (* step 3728: P TDN *)
  apply (hsteps_trans _ (HB [194603524; 34706888; 5914039; 766483; 450144; 65401; 9011; 1391; 225; 48; 5] 299764540 1 4 ((350944091, 2) :: (1, 1) :: repeat (1, 2) 1725072764 ++ (1426706678, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1)).
  {
    apply (sTDN [194603524; 34706888; 5914039; 766483; 450144; 65401; 9011; 1391; 225; 48; 5] 299764540 ((350944091, 2) :: (1, 1) :: repeat (1, 2) 1725072764 ++ (1426706678, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1).
  }
  (* step 3729: sTUP *)
  apply (hsteps_trans _ (HC [194603524; 34706888; 5914039; 766483; 450144; 65401; 9011; 1391; 225; 48; 5] 299764540 3 2 ((350944089, 2) :: (1, 1) :: repeat (1, 2) 1725072764 ++ (1426706678, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1)).
  {
    rewrite NUM67X500.
    apply (sTUP [194603524; 34706888; 5914039; 766483; 450144; 65401; 9011; 1391; 225; 48; 5] 299764540 4 350944091 2 ((1, 1) :: repeat (1, 2) 1725072764 ++ (1426706678, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1); closearith.
  }
  (* step 3730: CLEANG_odd 175472043 *)
  rewrite NUM67X501.
  rewrite NUM67X502.
  replace (repeat (1, 2) 1 ++ (1, 1) :: repeat (1, 2) 1725072764 ++ (1426706678, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) with ((1, 2) :: (1, 1) :: repeat (1, 2) 1725072764 ++ (1426706678, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) by sec_eq.
  apply (CLEANG_odd 175472043 [194603524; 34706888; 5914039; 766483; 450144; 65401; 9011; 1391; 225; 48; 5] 299764540 ((1, 1) :: repeat (1, 2) 1725072764 ++ (1426706678, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1); exact P67s3730.
Qed.

(* CASCADE67ef: steps 3731-3731 of the CASCADE67 chain. *)
