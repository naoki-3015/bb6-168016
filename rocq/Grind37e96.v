Require Import Arith Lia.

(* NUM69X factored numeral identities (chunk 185). *)
Lemma NUM69X279 : 41106488 = S 41106487.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
