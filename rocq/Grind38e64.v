Require Import Arith Lia.

(* NUM70X factored numeral identities (chunk 67). *)
Lemma NUM70X379 : 145219797 = S (S 145219795).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
