Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 494). *)
Lemma NUM75X678 : 56212484 = 2 * 8963458 + 38285568.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
