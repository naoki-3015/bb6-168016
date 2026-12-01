Require Import Arith Lia.
Require Import Grind43h.
Lemma P75u18373 : 1 <= 8859166659.
Proof. cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc]. try (rewrite !Nat.tail_mul_spec). nia. Qed.
Lemma P75s5305 : 19142780 + 1 <= 19437594.
Proof. cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc]. try (rewrite !Nat.tail_mul_spec). nia. Qed.
