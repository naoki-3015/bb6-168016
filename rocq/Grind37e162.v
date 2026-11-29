Require Import Arith Lia.

(* NUM69X factored numeral identities (chunk 78). *)
Lemma NUM69X756 : 325197963 = 325197965 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
