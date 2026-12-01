Require Import Arith Lia.

(* NUM74X factored numeral identities (chunk 262). *)
Lemma NUM74X875 : 42313755 = 42313757 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
