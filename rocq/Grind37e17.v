Require Import Arith Lia.

(* NUM69X factored numeral identities (chunk 113). *)
Lemma NUM69X601 : 125120450 = 125120452 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
