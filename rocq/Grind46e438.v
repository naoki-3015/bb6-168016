Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 409). *)
Lemma NUM78X796 : 1500824411 = S 1500824410.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
