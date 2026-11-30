Require Import Arith Lia.

(* NUM72X factored numeral identities (chunk 228). *)
Lemma NUM72X371 : 71342125 = 2 * 35671061 + 3.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
