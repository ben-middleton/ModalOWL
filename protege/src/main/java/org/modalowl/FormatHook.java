package org.modalowl;

import org.protege.editor.core.editorkit.plugin.EditorKitHook;
import org.protege.editor.owl.OWLEditorKit;

public final class FormatHook extends EditorKitHook {
    private EditorSyntax syntax;
    private DesktopParsers parsers;
    public void initialise() throws Exception {
        OWLEditorKit kit = (OWLEditorKit)getEditorKit();
        ModalFormats.install(kit.getOWLModelManager().getOWLOntologyManager());
        syntax = new EditorSyntax(kit.getOWLModelManager(),kit.getOWLWorkspace().getKeyWordColorMap());
        try { parsers = DesktopParsers.install(); }
        catch (Exception e) { syntax.close(); throw e; }
    }
    public void dispose() throws Exception {
        if (parsers != null) parsers.close();
        if (syntax != null) syntax.close();
    }
}
