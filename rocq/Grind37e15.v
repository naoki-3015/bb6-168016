Require Import Arith Lia.

(* NUM69X factored numeral identities (chunk 111). *)
Lemma NUM69X577 : 125120454 = S 125120453.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
