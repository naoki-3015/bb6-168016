Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 892). *)
Lemma NUM78X708 : 95536287 = S 95536286.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
