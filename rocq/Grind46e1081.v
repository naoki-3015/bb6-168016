Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 989). *)
Lemma NUM78X1194 : 64769828 = 2 * 32384912 + 4.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
