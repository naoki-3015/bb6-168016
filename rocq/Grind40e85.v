Require Import Arith Lia.

(* NUM72X factored numeral identities (chunk 175). *)
Lemma NUM72X160 : 229357601 = 2 * 11286815 + 206783971.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
