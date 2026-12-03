Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 815). *)
Lemma NUM78X514 : 158726504 = S 158726503.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
