Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 478). *)
Lemma NUM78X3147 : 928263184 = S 928263183.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
