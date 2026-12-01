Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 380). *)
Lemma NUM75X1467 : 137595090 = 2 * 33947312 + 69700466.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
