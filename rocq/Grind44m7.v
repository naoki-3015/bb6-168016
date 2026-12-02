Require Import Arith Lia.
Require Import Grind44h.
Lemma P76s2269 : 119522922620 <= 149080630234.
Proof. cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc]. try (rewrite !Nat.tail_mul_spec). nia. Qed.
Lemma P76s1605 : 19127371 <= 21447116.
Proof. cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc]. try (rewrite !Nat.tail_mul_spec). nia. Qed.
