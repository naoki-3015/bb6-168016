Require Import Arith Lia.

(* NUM74X factored numeral identities (chunk 264). *)
Lemma NUM74X881 : 42313751 = 42313753 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
