Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 240). *)
Lemma NUM75X339 : 595875326 = 2 * 297937661 + 4.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
