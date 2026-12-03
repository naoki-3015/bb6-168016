Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 839). *)
Lemma NUM78X2181 : 121665943 = S 121665942.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
