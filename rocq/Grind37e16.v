Require Import Arith Lia.

(* NUM69X factored numeral identities (chunk 112). *)
Lemma NUM69X579 : 125120454 = S 125120453.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
