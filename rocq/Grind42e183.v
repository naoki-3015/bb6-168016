Require Import Arith Lia.

(* NUM74X factored numeral identities (chunk 263). *)
Lemma NUM74X880 : 42313753 = 42313755 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
