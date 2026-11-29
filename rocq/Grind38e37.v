Require Import Arith Lia.

(* NUM70X factored numeral identities (chunk 42). *)
Lemma NUM70X383 : 1181183950 = 2 * 590591973 + 4.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
