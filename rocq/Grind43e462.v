Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 514). *)
Lemma NUM75X2344 : 51104428 = S 51104427.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
