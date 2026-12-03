Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 487). *)
Lemma NUM78X3479 : 893407603 = 893407605 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
