Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 874). *)
Lemma NUM78X3184 : 105684736 = 105684738 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
