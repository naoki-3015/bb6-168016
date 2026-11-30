Require Import Arith Lia.

(* NUM72X factored numeral identities (chunk 143). *)
Lemma NUM72X683 : 476269109 = 2 * 78435246 + 319398617.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
