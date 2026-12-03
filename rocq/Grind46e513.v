Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 477). *)
Lemma NUM78X3369 : 975036715 = 2 * 40814553 + 893407609.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
