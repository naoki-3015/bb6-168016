Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 539). *)
Lemma NUM78X4662 : 725067516 = 2 * 362533756 + 4.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
