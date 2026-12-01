Require Import Arith Lia.

(* NUM74X factored numeral identities (chunk 227). *)
Lemma NUM74X335 : 78674488 = 78674490 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
