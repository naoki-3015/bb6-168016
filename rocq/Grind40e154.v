Require Import Arith Lia.

(* NUM72X factored numeral identities (chunk 237). *)
Lemma NUM72X403 : 60271744 = 2 * 9604575 + 41062594.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
