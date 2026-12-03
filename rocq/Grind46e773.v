Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 710). *)
Lemma NUM78X3791 : 262069798 = S 262069797.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
