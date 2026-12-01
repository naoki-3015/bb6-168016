Require Import Arith Lia.

(* NUM74X factored numeral identities (chunk 159). *)
Lemma NUM74X563 : 320447342 = 320447343 - 1.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
