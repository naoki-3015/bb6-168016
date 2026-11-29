Require Import Arith Lia.

(* NUM70X factored numeral identities (chunk 43). *)
Lemma NUM70X385 : 1181183950 = S 1181183949.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
