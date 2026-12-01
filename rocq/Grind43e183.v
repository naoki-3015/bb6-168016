Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 263). *)
Lemma NUM75X408 : 348981805 = 2 * 10094392 + 328793021.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
