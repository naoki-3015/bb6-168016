Require Import Arith Lia.

(* NUM72X factored numeral identities (chunk 152). *)
Lemma NUM72X713 : 319398616 = 2 * 159699304 + 8.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
