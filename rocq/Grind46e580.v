Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 537). *)
Lemma NUM78X4670 : 725067518 = S 725067517.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
