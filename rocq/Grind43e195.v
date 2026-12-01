Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 274). *)
Lemma NUM75X340 : 312397063 = S 312397062.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
