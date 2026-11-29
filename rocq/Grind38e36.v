Require Import Arith Lia.

(* NUM70X factored numeral identities (chunk 41). *)
Lemma NUM70X381 : 1181183950 = 1181183951 - 1.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
