Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 759). *)
Lemma NUM78X3520 : 213124186 = 213124187 - 1.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
