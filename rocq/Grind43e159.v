Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 241). *)
Lemma NUM75X341 : 595875326 = S 595875325.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
