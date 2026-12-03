Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 413). *)
Lemma NUM78X806 : 1500824410 = S 1500824409.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
